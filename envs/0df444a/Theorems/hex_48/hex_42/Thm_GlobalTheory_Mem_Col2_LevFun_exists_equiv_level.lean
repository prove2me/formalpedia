-- Prove2me | Theorems.hex_48.hex_42.Thm_GlobalTheory_Mem_Col2_LevFun_exists_equiv_level
-- name    : GlobalTheory.Mem.Col2.LevFun.exists_equiv_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:40:23.400917+00:00
-- url     : https://prove2.me/theorems/484230a2-c55f-5d56-91c3-547c6bb7e1a9
-- title:
--   Lev Fun: exists equiv level
-- statement:
--   The Lev Fun construction uses the exists equiv level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L211-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L211-L250

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
variable (hc : CMData F E) {n : ℕ} [NeZero n] {ST : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝓞 E}

theorem GlobalTheory.Mem.Col2.LevFun.exists_equiv_level {T f₀ : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {J : Matrix (Fin n) (Fin n) E}
    (S : StepLevel F E hc.sig J T f₀ bad) (hJ : J = 1) (hLb : S.Lb = baseLb E n ST) (h : BasePi ST π) (hP : P ∈ ST)
    (hv : (T : 𝓞 F) ∈ v.asIdeal) (hov : IsOver v P) (hT : T.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = T)
    (hπ : ∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb)),
      t'.1 = (fun a => inclE (F := F) (v.adicCompletion F) (π : E) * t.1 a) → S.fT v hv t' = 0) :
    ∃ e : S.fM v hv ≃+ (𝓞 E ⧸ P.asIdeal),
      (∀ {SG Q : Finset (HeightOneSpectrum (𝓞 E))} (p : DecoF E n ST SG Q) (y k : GL (Fin n) (AfE F E)), IsPtOf hc (y * k) p →
        (∀ r j : Fin n, r.1 + 1 = n → HasRes P (adAt F P ((k⁻¹ : GL (Fin n) (AfE F E)).1 r j))
          (if j = r then Ideal.Quotient.mk P.asIdeal (cO E π) else 0)) →
        ∀ (z : Fin n → E) (s : 𝓞 E), s • z ∈ p.deco.1.N →
        ∀ hz : ((bc (prV (E := E) v) y)⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈
          latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb)),
        p.deco.1.f ⟨P, hP⟩ (s • z) = Ideal.Quotient.mk P.asIdeal s * e (S.fT v hv ⟨_, hz⟩)) ∧
      ∀ (x : Fin n → E) (j : Fin n) (r : 𝓞 E)
        (t : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb))),
        j.1 + 1 = n → t.1 = (fun s => inclE (F := F) (v.adicCompletion F) (x s)) → (r : E) = star (π : E) * x j →
        e (S.fT v hv t) = Ideal.Quotient.mk P.asIdeal r := by sorry
