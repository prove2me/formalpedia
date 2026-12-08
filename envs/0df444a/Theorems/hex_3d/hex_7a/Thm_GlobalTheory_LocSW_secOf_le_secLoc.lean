-- Prove2me | Theorems.hex_3d.hex_7a.Thm_GlobalTheory_LocSW_secOf_le_secLoc
-- name    : GlobalTheory.LocSW.secOf_le_secLoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:08:41.885641+00:00
-- url     : https://prove2.me/theorems/3d7a5b85-3f7c-5ff0-9789-69755f08496c
-- title:
--   Loc SW: sec Of le sec Loc
-- statement:
--   The Loc SW construction uses the sec Of le sec Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L217-L218

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] [Invertible (2 : R)]
  (σ : E →ₐ[F] E) {n m : ℕ} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ} {hQ : Q = StdUnn.blk4 0 1 (-1) 0} {C : TestClass R} {ψ : AddChar R ℂ} {JA : Matrix (Fin m) (Fin m) (R ⊗[F] E)}
  {χ : (R ⊗[F] E)ˣ →* Circle} {κ : Type} [Fintype κ] {d : LocDbx σ JA Q κ}
  {om : UG (conjR R σ) (JR R Q) →* Module.End ℂ ((κ → R) → ℂ)} {l : ((κ → R) → ℂ) →ₗ[ℂ] ℂ} {K : Subgroup (HA R σ Q)}
  {f : HA R σ Q → ℂ}

theorem GlobalTheory.LocSW.secOf_le_secLoc (h : IsLocModel σ C ψ JA χ d om) (hl : IsYAdm σ C ψ d l) :
    secOf σ hQ C om l K ≤ secLoc σ hQ C ψ JA χ K := by sorry
