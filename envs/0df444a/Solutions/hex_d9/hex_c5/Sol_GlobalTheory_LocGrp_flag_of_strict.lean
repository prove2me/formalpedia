-- Prove2me | solution 1 for GlobalTheory.LocGrp.flag_of_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:33:36.859406+00:00
-- url     : https://prove2.me/submissions/cc0385ec-caed-47ec-ab79-3f6f1688a165

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_ac.hex_07.Thm_GlobalTheory_LocGrp_isLoc_inv
import Theorems.hex_39.hex_a3.Thm_P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_LocGrp_mem_flagN
import Theorems.hex_09.hex_9f.Thm_GlobalTheory_LocGrp_strict_inv
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_LocGrp_transfer
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
namespace GlobalTheory.LocGrp
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
    (F₀ : Frame k S₀.rank Y₀) (F : Frame k S.rank Y) (τ : Y₀ ⊕ (Fin ρ ⊕ Fin ρ) → Y) (hτ : Function.Surjective τ)
    (t : Y₀ ⊕ (Fin ρ ⊕ Fin ρ) → k) (ht : ∀ r z, F.β r (τ z) = t z * wβ p d F₀ r z) (l : Y → ℕ)
    (hl : ∀ z, l (τ z) = wlev Y₀ ρ z) {g : GA D S} {q : GL Y k} (hg : p.IsLoc F g q)
    (hq : ∀ r s, l s ≤ l r → (q.val - 1) r s = 0) : g ∈ flagN d := by
  have key : ∀ {g : GA D S} {q : GL Y k}, p.IsLoc F g q → (∀ r s, l s ≤ l r → (q.val - 1) r s = 0) →
      Tri p d F₀ ((mt S g).map p.π - 1) := fun {g q} hg hq z z' hz => by
    have e : (mt S g).map p.π - 1 = F.β * (q.val - 1) * F.γ := by
      rw [hg.2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.βγ]
    rw [e]
    exact transfer F.γβ (wγ_wβ p d F₀) τ hτ t ht _ z z' (hq _ _ (by rw [hl, hl]; exact hz))
  exact mem_flagN hg.1 (key hg hq) (key (isLoc_inv p hg) (strict_inv l q hq))
end GlobalTheory.LocGrp
