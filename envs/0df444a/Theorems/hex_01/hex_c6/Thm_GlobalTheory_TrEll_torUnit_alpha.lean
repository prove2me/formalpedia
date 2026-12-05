-- Prove2me | Theorems.hex_01.hex_c6.Thm_GlobalTheory_TrEll_torUnit_alpha
-- name    : GlobalTheory.TrEll.torUnit_alpha
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:43:30.151802+00:00
-- url     : https://prove2.me/theorems/01c6806e-fb05-5f6b-b80b-4cacddbfe5ef
-- title:
--   Tr Ell: tor Unit alpha
-- statement:
--   The Tr Ell construction uses the tor Unit alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L21-L25

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]

theorem GlobalTheory.TrEll.torUnit_alpha :
    (torUnit (diagH (star' P) (one₁ P) k (alphaRat P))).1 = (1 : k) ⊗ₜ[F] alpha P := by sorry
