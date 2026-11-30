-- Prove2me | Theorems.hex_3a.hex_cb.Thm_GlobalTheory_OverCompare_map_eq_primeOf
-- name    : GlobalTheory.OverCompare.map_eq_primeOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:56.93513+00:00
-- url     : https://prove2.me/theorems/3acb50dd-93c7-58a3-b5f7-8b0fa0b5be6b
-- title:
--   Over Compare: map eq prime Of
-- statement:
--   The Over Compare construction uses the map eq prime Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L243-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L243-L292

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.OverCompare.map_eq_primeOf (p : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
    (hp : ∀ x ∈ intV E v, Valued.v (p x) ≤ 1)
    (h1 : ∀ a : v.adicCompletion F, p ((1 : E) ⊗ₜ[F] a) = a)
    (q : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
    (hq : ∀ x ∈ intV E v, Valued.v (q x) ≤ 1)
    (hsur : ∀ a b, Valued.v a ≤ 1 → Valued.v b ≤ 1 → ∃ x ∈ intV E v, p x = a ∧ q x = b)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y)
    (P Q : HeightOneSpectrum (𝓞 E)) (hne : P ≠ Q)
    (hP : ∀ a : 𝓞 E, a ∈ P.asIdeal ↔ Valued.v (p ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1)
    (hQ : ∀ a : 𝓞 E, a ∈ Q.asIdeal ↔ Valued.v (q ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F))) < 1) :
    P.asIdeal.map (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v) = GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.primeOf p := by sorry
