-- Prove2me | solution 1 for Formalism.L2.Col.decoRaw_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:50:28.755268+00:00
-- url     : https://prove2.me/submissions/e0a83c8d-eeb4-474a-963a-fb39f5384525

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_59.hex_56.Thm_Formalism_L2_Col_rlc_mem_hat_baseLb
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hx : x ∈ UAd hc n) :
    (decoRaw ST SG x).L = Formalism.UG.CS.globLat x (baseLb E n ST) := by
  classical
  have hok := decorated_lattice_exists hc n ST SG x hx
  ext v
  rw [hok.mem_L]
  have hg : v ∈ Formalism.UG.CS.globLat x (baseLb E n ST) ↔
      pullV x v ∈ Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST) := Iff.rfl
  rw [hg, rlc_mem_hat_baseLb]
  have hf : ∀ (h : ∀ i, pullV x v i ∈ Formalism.L2.Herm.intAf F E) (P : ST),
      (decoRaw ST SG x).f P v = Formalism.L2.DIV.resS F P.1 ⟨pullV x v (lastIdx n), h _⟩ := by
    intro h P
    have hv : v ∈ Formalism.UG.CS.globLat x (stdLat E n) := (mem_globLat x v).2 h
    show (if v ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) then
      redA P.1 (pullV x v (lastIdx n)) else 0) = _
    rw [if_pos (le_locP _ _ hv), redA_int]
  constructor
  · rintro ⟨hN, h0⟩
    have h := (mem_globLat x v).1 hN
    exact ⟨h, fun P hP => by rw [← hf h ⟨P, hP⟩]; exact h0 ⟨P, hP⟩⟩
  · rintro ⟨h, h0⟩
    exact ⟨(mem_globLat x v).2 h, fun P => by rw [hf h P]; exact h0 P.1 P.2⟩
end Formalism.L2.Col
