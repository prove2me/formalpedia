-- Prove2me | Theorems.hex_20.hex_2c.Thm_GlobalTheory_ChainPts_LatLie_mono_comp_of_exact
-- name    : GlobalTheory.ChainPts.LatLie.mono_comp_of_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:23:50.542706+00:00
-- url     : https://prove2.me/theorems/202c67b8-fcee-5c03-8779-faa98bdb1725
-- title:
--   Lat Lie: mono comp of exact
-- statement:
--   The Lat Lie construction uses the mono comp of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharP.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharP.lean#L31-L40

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_e7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharP
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.LatLie
open GlobalTheory.ChainPts.FrameNorm
open GlobalTheory.Twist (resM_resM resM_smul app_resM)
open GlobalTheory.VB (IsFrame)

theorem GlobalTheory.ChainPts.LatLie.mono_comp_of_exact {C : Type*} [Category C] [Abelian C] {I P Q E E' : C} (ι : I ⟶ P) (f : P ⟶ Q) (g : P ⟶ E)
    (k : E' ⟶ P) (hk : k ≫ f = 0) (hι : ι ≫ g = 0) (ex : (ShortComplex.mk k f hk).Exact) [Mono ι] [Mono (k ≫ g)] :
    Mono (ι ≫ f) := by sorry
