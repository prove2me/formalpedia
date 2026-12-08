-- Prove2me | solution 1 for GlobalTheory.LocGrp.mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:56:19.395396+00:00
-- url     : https://prove2.me/submissions/cd8cd3e5-5f57-476d-a103-4a9417d468e3

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_LocGrp_isLoc_unique
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_LocGrp_exists_hom
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_84.hex_07.Thm_GlobalTheory_SplitCoord_exists_hom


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
theorem _root_.solution {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] {c a : ℕ} (F : Frame k S.rank (n ⊕ Fin c))
    (H : Subgroup (GA D S)) (h1 : ∀ g₀ : GL n k, ∃ g ∈ H, p.IsLoc F g (embX c g₀))
    (h2 : ∀ g q, InN a q → p.IsLoc F g q → g ∈ H) {g : GA D S} {q : GL (n ⊕ Fin c) k} (hq : q ∈ R k n c a)
    (hg : p.IsLoc F g q) : g ∈ H := by
  obtain ⟨φ, hφ⟩ := exists_hom p F
  have hle : R k n c a ≤ H.comap φ := by
    refine sup_le ?_ ((Subgroup.closure_le _).2 fun x hx => h2 _ x hx (hφ x))
    rintro _ ⟨g₀, rfl⟩
    obtain ⟨x, hx, hx'⟩ := h1 g₀
    change φ _ ∈ H
    rwa [isLoc_unique p (hφ _) hx']
  rw [isLoc_unique p hg (hφ q)]
  exact hle hq
end GlobalTheory.LocGrp
