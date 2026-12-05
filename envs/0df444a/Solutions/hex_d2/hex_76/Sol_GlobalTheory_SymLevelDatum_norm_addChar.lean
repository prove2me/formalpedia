-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.norm_addChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:46:32.803449+00:00
-- url     : https://prove2.me/submissions/b9528940-9588-475e-9d22-250fcd77ca53

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Theorems.hex_fb.hex_17.Thm_GlobalTheory_SymLevelDatum_finite_res
import Theorems.hex_b7.hex_9d.Thm_GlobalTheory_SymLevelDatum_norm_eq_one_of_finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {K : Type} [Field K]
omit [StarRing E]
theorem solution (σ : K →+* ℂ) (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (a : 𝓞 E ⧸ P.asIdeal) : ‖σ (ψ a)‖ = 1 := by
  have := finite_res P
  exact norm_eq_one_of_finite (σ.toMonoidHom.comp ψ.toMonoidHom) (Multiplicative.ofAdd a)
