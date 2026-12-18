-- Prove2me | Theorems.hex_45.hex_ad.Thm_GlobalTheory_OpenOmega_exists_isOmega_of_isOpenNearZero
-- name    : GlobalTheory.OpenOmega.exists_isOmega_of_isOpenNearZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:04:45.128584+00:00
-- url     : https://prove2.me/theorems/45ad51b5-616e-5376-b27f-c973fdacc4b7
-- title:
--   Open Omega: exists is Omega of is Open Near Zero
-- statement:
--   The Open Omega construction uses the exists is Omega of is Open Near Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOmegaComparisonNearZero.lean#L31-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOmegaComparisonNearZero.lean#L31-L75

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_c8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEq
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDual
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_8f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCotangentFrameSmoothGroupScheme
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsInjectiveOpenNearZeroStatement
import Definitions.hex_2b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsSurjectiveOpenNearZeroStatement
import Definitions.hex_4b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPropertyOfTorsionBijectiveStatement
import Definitions.hex_d1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionMapSurjectiveStatement
import Definitions.hex_e0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPowStatement
import Definitions.hex_c3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestrictionStatement
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTorsionPointEvaluationStatement
import Definitions.hex_db.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiePairingEqInvariantDifferentialStatement
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega

theorem GlobalTheory.OpenOmega.exists_isOmega_of_isOpenNearZero : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [CharZero R] (G : Over (Sp R)) [GrpObj G]
    [IsCommMonObj G], IsSemiAbelian G → ∀ (GG : PDivGroup p R) (θ : TorsionMap G GG), θ.IsOpenNearZero →
    ∃ c : Pdiv.omega G →ₗ[R] GG.omega, θ.IsOmega c := by sorry
