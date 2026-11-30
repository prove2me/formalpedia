-- Prove2me | solution 1 for GlobalTheory.T.character_lattice_fibre_ideal_locally_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:51.819349+00:00
-- url     : https://prove2.me/submissions/c32cc1fd-724e-4020-ac45-d9fefa0d27cf

import Mathlib
import Definitions.hex_b8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_57.hex_50.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFreeStatement
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_b8.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → D.Good₂ R p χ → (∀ τ i, LocFree R 1 (D.dId R p (χ τ) i)) ∧ ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ τ i, (D.bc RC).dId RC p (fun a => algebraMap Ω C (χ τ a)) i = spanOver RC (algebraMap Ω C '' D.dId R p (χ τ) i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.main | exact GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.main <;> assumption)
end _root_.GlobalTheory.T
