-- Prove2me | solution 1 for ForgetAlt.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:28.571163+00:00
-- url     : https://prove2.me/submissions/ec3590c6-dba1-423e-9796-1920cf1aa131

import Definitions.hex_79.hex_7d.Def_ForgetAltPkA_L03_002
import Definitions.hex_58.hex_57.Def_ForgetAltPkB_L02_001
import Definitions.hex_3d.hex_b2.Def_ForgetAltPkC_L03_002
import Definitions.hex_48.hex_69.Def_ForgetAltPkD_L03_002
import Definitions.hex_6d.hex_c7.Def_ForgetAltPkE_L04_003
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open Light Light.Compiler ForgetAlt
def allBodies : List (ℕ × Stmt) :=
  [(0, mainBody), (1, phase1Body), (2, phase2Body)] ++ IN.bodies ++ CDR.bodies ++ ABD.bodies ++
    PARSE.bodies ++ MIE.bodies ++ EMIT.bodies
def theProg : Program := progOf allBodies
theorem allNodup : (allBodies.map Prod.fst).Nodup := by decide
theorem hb {bs : List (ℕ × Stmt)} {lo hi : ℕ} (hr : InRange bs lo hi) (hhi : hi ≤ 100)
    (hsub : ∀ p ∈ bs, p ∈ allBodies) : HasBodies theProg bs :=
  hasBodies_of allNodup hsub (fun p hp => by have := hr p hp; omega)
theorem final (T : ℕ → ℕ → ℕ) (A : List EndStatement.Instr) (bA CA : ℕ) :
    ∃ (B : List EndStatement.Instr) (b C : ℕ), ∀ mx : Bool,
      DPRunsWithin mx A bA (fun N I => CA * (T N (I.arcs.length + I.bridges.length) + 1)) →
        AugRunsWithin mx B b
          (fun n x => C * (Tenv T n x.edges.length + x.edges.length * Nat.log 2 n + 1)) := by
  have hIN := IN.ok
  have hCD := CDR.ok CDM.acd_correct MG1.extRep
  have hABD := ABD.ok MG1.hasAug MG1.freeDist MG1.extRep
  have hPA := PARSE.ok
  have hMI := MIE.ok MG1.extRep
  have hEM := EMIT.ok MG1.extRep
  obtain ⟨K1, hK1⟩ := LT.phase1_ok _ _ _ hIN hCD hABD
  obtain ⟨K2, hK2⟩ := LT.phase2_ok (FIN.ok' MG1.dpIff MG1.noAug MG1.sapSum MG1.freeDist)
    MG2.modParOk MG1.dpIff _ _ _ hPA hMI hEM
  have e0 : theProg[0]? = some mainBody :=
    progOf_get (p := (0, mainBody)) allNodup (by
      simp only [allBodies, List.cons_append]; exact List.mem_cons_self) (by norm_num)
  have e1 : theProg[1]? = some phase1Body :=
    progOf_get (p := (1, phase1Body)) allNodup (by
      simp only [allBodies, List.cons_append]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by norm_num)
  have e2 : theProg[2]? = some phase2Body :=
    progOf_get (p := (2, phase2Body)) allNodup (by
      simp only [allBodies, List.cons_append]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by norm_num)
  exact assemble (P := theProg) e0 e1 e2
    (by decide +kernel) (by decide +kernel)
    (hb hIN.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    (hb hCD.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    (hb hABD.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    (hb hPA.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    (hb hMI.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    (hb hEM.1 (by norm_num) (fun p hp => by simp [allBodies, hp]))
    hK1 hK2 LT.skip_ok (LT.mu4_ok MG1.encDP) MG1.dpValid MG1.sizes EMU.emu EMU.ok T A bA CA
end ForgetAlt.FA.Glue
open ForgetAlt in
theorem solution (T : ℕ → ℕ → ℕ) (A : List EndStatement.Instr) (bA CA : ℕ)
    (hA : DPRunsWithin false A bA
      (fun N I => CA * (T N (I.arcs.length + I.bridges.length) + 1))) :
    ∃ (B : List EndStatement.Instr) (b C : ℕ),
      AugRunsWithin false B b
        (fun n x => C * (Tenv T n x.edges.length + x.edges.length * Nat.log 2 n + 1)) ∧
      (DPRunsWithin true A bA (fun N I => CA * (T N (I.arcs.length + I.bridges.length) + 1)) →
        AugRunsWithin true B b
          (fun n x => C * (Tenv T n x.edges.length + x.edges.length * Nat.log 2 n + 1))) := by
  obtain ⟨B, b, C, h⟩ := ForgetAlt.FA.Glue.final T A bA CA
  exact ⟨B, b, C, h false hA, h true⟩
