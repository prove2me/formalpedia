-- Prove2me | Theorems.hex_14.hex_46.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__letter_4ba419c44e00
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_tr__letter_4ba419c44e00
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:45.214933+00:00
-- url     : https://prove2.me/theorems/1446654b-bd5d-5bd1-8233-4d86144a1111
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br tr  letter 4ba419c44e00: P2 M Formalism Main Notions Wach Coordinates Br tr  letter 4ba419c44e00
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br tr  letter 4ba419c44e00 construction uses the P2 M Formalism Main Notions Wach Coordinates Br tr  letter 4ba419c44e00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L119-L124

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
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
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_tr__letter_4ba419c44e00 (T : LocLat G Qp LL O) (i : ZMod n) (x : W.DD T)
    (hx : (letE i : LetA O n) • x = x) : (letE i : LetA O n) • trΔ W T x = trΔ W T x := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«trΔ_letter» := P2M_Formalism_MainNotions_WachCoordinates_Br_tr__letter_4ba419c44e00
