-- Prove2me | Theorems.hex_10.hex_dc.Thm_GlobalTheory_TrEll_ha_ext
-- name    : GlobalTheory.TrEll.ha_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:48:04.860021+00:00
-- url     : https://prove2.me/theorems/10dc513c-927f-565c-88e5-34077f4735dd
-- title:
--   Tr Ell: ha ext
-- statement:
--   The Tr Ell construction uses the ha ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L162-L167

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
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
variable {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TrEll.ha_ext {a b : HA k σ J}
    (h : ((HA.mat k σ J a : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) = HA.mat k σ J b) :
    a = b := by sorry
