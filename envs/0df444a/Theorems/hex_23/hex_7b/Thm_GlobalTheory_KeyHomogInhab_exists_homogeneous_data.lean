-- Prove2me | Theorems.hex_23.hex_7b.Thm_GlobalTheory_KeyHomogInhab_exists_homogeneous_data
-- name    : GlobalTheory.KeyHomogInhab.exists_homogeneous_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:19:11.655243+00:00
-- url     : https://prove2.me/theorems/237bfe3f-9adc-5953-ba6c-4bba3f7991b0
-- title:
--   Key Homog Inhab: exists homogeneous data
-- statement:
--   The Key Homog Inhab construction uses the exists homogeneous data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsHomogeneousData.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsHomogeneousData.lean#L13-L21

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyHomogInhab

theorem GlobalTheory.KeyHomogInhab.exists_homogeneous_data : ∀ (K : Type) [Field K] (x : KeyIn K), ∀ (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K), a ≠ 0 → M.det ≠ 0 → ∃ (th' : x.P.L.Sec) (_ : ∀ s : Sp K, ∃ y : x.P.A.left, x.P.A.hom y = s ∧ y ∈ Out.nonzeroLocus th') (v' : Fin x.P.g → (epsR K ⟶ x.P.A)), IsLieBasis v' ∧ (∀ i, LB.Sec.f th' i = constFn x.P.A.hom _ a * LB.Sec.f x.th i) ∧ ∀ i, IsLieComb (M i) x.v (v' i) := by sorry
