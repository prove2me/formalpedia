-- Prove2me | Theorems.hex_2b.hex_16.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Pp___324e204b7f9e
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_Pp___324e204b7f9e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:01.822183+00:00
-- url     : https://prove2.me/theorems/2b16b781-6b99-432b-96e9-7572609f591d
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br Pp   324e204b7f9e: P2 M Formalism Main Notions Wach Coordinates Br Pp   324e204b7f9e
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br Pp   324e204b7f9e construction uses the P2 M Formalism Main Notions Wach Coordinates Br Pp   324e204b7f9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L388-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L388-L395

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_Pp___324e204b7f9e {a : PowerSeries O'} (ha : a ∈ Pp B') : B'.φ a ∈ Pp B' := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«Pp_φ» := P2M_Formalism_MainNotions_WachCoordinates_Br_Pp___324e204b7f9e
