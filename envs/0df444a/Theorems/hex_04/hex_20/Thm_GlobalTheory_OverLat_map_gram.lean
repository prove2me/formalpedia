-- Prove2me | Theorems.hex_04.hex_20.Thm_GlobalTheory_OverLat_map_gram
-- name    : GlobalTheory.OverLat.map_gram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:13:26.837232+00:00
-- url     : https://prove2.me/theorems/04206c99-caec-589d-baeb-2a9d33a1068c
-- title:
--   Over Lat: map gram
-- statement:
--   The Over Lat construction uses the map gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L215-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L215-L221

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}

theorem GlobalTheory.OverLat.map_gram {A K : Type} [CommRing A] [CommRing K] (τ : A →+* A) (p q : A →+* K)
    (h : ∀ a, p (τ a) = q a) (X J Y Z : Matrix (Fin k) (Fin k) A) (H : cT τ X * J * Y = Z) :
    (X.map q)ᵀ * J.map p * Y.map p = Z.map p := by sorry
