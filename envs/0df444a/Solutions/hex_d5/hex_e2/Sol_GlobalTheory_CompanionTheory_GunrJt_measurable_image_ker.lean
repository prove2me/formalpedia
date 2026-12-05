-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrJt.measurable_image_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:02.248887+00:00
-- url     : https://prove2.me/submissions/64baf908-70a6-4f97-9ce0-cfdaa57ee975

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_3c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramifiedStatement
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Theorems.hex_14.hex_e4.Thm_GlobalTheory_CompanionTheory_GunrJt_image_ker
import Theorems.hex_a6.hex_3e.Thm_GlobalTheory_CompanionTheory_GunrJt_isOpen_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrJt
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
theorem solution (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) (k : ℕ) :
    MeasurableSet (emb S M n '' {x | redHom hG.pS k M n x = 0}) := by
  rw [image_ker hG k]
  have e : {Y : Fin n → Fin M → Fv F v ⊗[F] E | ∀ a i, (ϖ ^ k)⁻¹ • Y a i ∈ S} =
      ⋂ a, ⋂ i, (fun Y : Fin n → Fin M → Fv F v ⊗[F] E => Y a i) ⁻¹' {z | (ϖ ^ k)⁻¹ • z ∈ S} := by
    ext Y
    simp
  rw [e]
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun i => ?_
  exact ((measurable_pi_apply i).comp (measurable_pi_apply a)) (isOpen_scaled hG _).measurableSet
