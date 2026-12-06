-- Prove2me | Theorems.hex_0d.hex_e5.Thm_P2M_UpperTheory_Lit_Drps_Kum_fontaineT_congr__481241561a8c
-- name    : P2M_UpperTheory_Lit_Drps_Kum_fontaineT_congr__481241561a8c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:36.258504+00:00
-- url     : https://prove2.me/theorems/0de55fdf-e218-57a2-aa5c-ca6051c5a397
-- title:
--   P2 M Upper Theory Lit Drps Kum fontaine T congr  481241561a8c: P2 M Upper Theory Lit Drps Kum fontaine T congr  481241561a8c
-- statement:
--   The P2 M Upper Theory Lit Drps Kum fontaine T congr  481241561a8c construction uses the P2 M Upper Theory Lit Drps Kum fontaine T congr  481241561a8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/CoeUntiltIterateLFlat.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/CoeUntiltIterateLFlat.lean#L145-L147

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps UpperTheory.Lit.Drps.Kum
variable {l : ℕ} [Fact l.Prime]
local notation "𝒪" => normInteger ℂ_[l]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[l]) l
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
variable {P : Formalism.BasicNotions.LocPrime l} (AI : Formalism.BasicNotions.LocAinf l P)
local notation "ε₀" => epsilon l

theorem P2M_UpperTheory_Lit_Drps_Kum_fontaineT_congr__481241561a8c {x y : 𝒪♭} (h : x = y) (hx : PreTilt.untilt x = 1) (hy : PreTilt.untilt y = 1) :
    fontaineT x hx = fontaineT y hy := by sorry

alias «UpperTheory».«Lit».«Drps».«Kum».«fontaineT_congr'» := P2M_UpperTheory_Lit_Drps_Kum_fontaineT_congr__481241561a8c
