-- Prove2me | Theorems.hex_35.hex_d4.Thm_GlobalTheory_ChainDesc_dvd_of_map_dvd_of_isIntegral
-- name    : GlobalTheory.ChainDesc.dvd_of_map_dvd_of_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:41:36.669783+00:00
-- url     : https://prove2.me/theorems/35d40fc3-4f34-538c-a252-d92a42ac270b
-- title:
--   Chain Desc: dvd of map dvd of is Integral
-- statement:
--   The Chain Desc construction uses the dvd of map dvd of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityBaseChangeProjective.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityBaseChangeProjective.lean#L19-L49

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_ab.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityBaseChangeProjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc

theorem GlobalTheory.ChainDesc.dvd_of_map_dvd_of_isIntegral {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B]
    [IsDomain A'] [IsIntegrallyClosed A'] [IsDomain B] [Algebra A A'] [Algebra A B]
    [Algebra.IsIntegral A B] (g : A' →+* B) (hg : Function.Injective g)
    (hc : ∀ a, g (algebraMap A A' a) = algebraMap A B a) (a x : A') (h : g a ∣ g x) : a ∣ x := by sorry
