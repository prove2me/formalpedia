-- Prove2me | Theorems.hex_26.hex_52.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge__A_cst_8cfc0ff11277
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge__A_cst_8cfc0ff11277
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:32:51.157534+00:00
-- url     : https://prove2.me/theorems/2652fda8-56d0-525d-bd99-5d7ec5f96e09
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Phi Bridge  A cst 8cfc0ff11277: P2 M Formalism Main Notions N Frobenius Power Series Phi Bridge  A cst 8cfc0ff11277
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Phi Bridge  A cst 8cfc0ff11277 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Phi Bridge  A cst 8cfc0ff11277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsPhiBridge.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsPhiBridge.lean#L81-L85

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
    [IsDomain O] [IsDiscreteValuationRing O]
open Formalism.MainNotions.N.FrobeniusPowerSeries.PhiBridge
variable {W : LocWach PD LL O v n} (Br : PhiBridge W)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge__A_cst_8cfc0ff11277 (F : PowerSeries O) : W.φA (Br.cst F) = Br.cst (Br.P.φ F) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«PhiBridge».«φA_cst» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge__A_cst_8cfc0ff11277
