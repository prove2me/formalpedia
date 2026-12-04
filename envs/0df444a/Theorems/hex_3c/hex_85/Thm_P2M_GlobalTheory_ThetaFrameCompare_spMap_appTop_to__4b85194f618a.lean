-- Prove2me | Theorems.hex_3c.hex_85.Thm_P2M_GlobalTheory_ThetaFrameCompare_spMap_appTop_to__4b85194f618a
-- name    : P2M_GlobalTheory_ThetaFrameCompare_spMap_appTop_to__4b85194f618a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:43.619224+00:00
-- url     : https://prove2.me/theorems/3c8517e7-e8c8-520a-8faf-2f3c803a90ce
-- title:
--   P2 M Global Theory Theta Frame Compare sp Map app Top to  4b85194f618a: P2 M Global Theory Theta Frame Compare sp Map app Top to  4b85194f618a
-- statement:
--   The P2 M Global Theory Theta Frame Compare sp Map app Top to  4b85194f618a construction uses the P2 M Global Theory Theta Frame Compare sp Map app Top to  4b85194f618a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L32-L34

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_ThetaFrameCompare_spMap_appTop_to__4b85194f618a {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (spMap f).appTop.hom (toΓ R a) = toΓ S (f a) := by sorry

alias «GlobalTheory».«ThetaFrameCompare».«spMap_appTop_toΓ» := P2M_GlobalTheory_ThetaFrameCompare_spMap_appTop_to__4b85194f618a
