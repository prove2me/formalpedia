-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ties_withTw_b48207d2d081
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:49:26.133439+00:00
-- url     : https://prove2.me/submissions/270aaf6c-9bde-4f52-936b-5fd05fe472ea

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
import Theorems.hex_1f.hex_6f.Thm_Formalism_BasicNotions_NTw_levelLetterCocycles_of_fact
import Theorems.hex_c5.hex_4c.Thm_Formalism_BasicNotions_twCoverPair_of
import Theorems.hex_b2.hex_5d.Thm_P2M_Formalism_BasicNotions_Examples__CD_cdScaleOf_tie_64b2462b285c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.MainNotions.S
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (W : TwGap D) (hcd : D.s.cdScale = CD.cdScaleOf D.cd) (hds : dsigTie D)
    (hper : ∀ u μ φ F, D.what₂.perCol u μ φ F = 0) (hB : ∀ u φ F, D.what₂.Bu u φ F = 0)
    (hFT : IsEmpty D.what₂.FT)
    (hgal : IsGalois ℚ ↥D.LL0 := by exact Formalism.BasicNotions.Examples₂.galTop _ rfl) :
    Ties (withTw D W) where
  cdScale_tie := fun n ε P Q e h1 h2 A hA => by
    show ((D.s.cdScale n ε : ENNReal) • Formalism.REAL.muG ε) A = D.cd.cd P Q _
    rw [hcd]
    exact CD.cdScaleOf_tie D.cd n ε P Q e h1 h2 A hA
  dsig_tie := hds
  bu_def := by
    intro u φ F
    exact (hB u φ _).trans (hper u _ φ _).symm
  tw_cover := twCoverPair_of (NTw.levelLetterCocycles_of_fact _ W.cover)
  ft_occ := fun σ => hFT.elim σ
  baseField_isGalois := hgal
end Formalism.BasicNotions.Examples₂
