-- Prove2me | Theorems.hex_27.hex_04.Thm_GlobalTheory_ChainPts_SysB_RingRes_omegaMap_polBC_hodgeTate
-- name    : GlobalTheory.ChainPts.SysB.RingRes.omegaMap_polBC_hodgeTate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:48:10.854483+00:00
-- url     : https://prove2.me/theorems/2704e317-fb7b-5e9f-8f5b-bdec32f8283b
-- title:
--   Ring Res: omega Map pol BC hodge Tate
-- statement:
--   The Ring Res construction uses the omega Map pol BC hodge Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L119-L124

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_68.hex_57.Thm_GlobalTheory_HeckeTate_IsUnimod_skew
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [CommRing A'] {GG : PDivGroup p A} {GG' : PDivGroup p A'}

theorem GlobalTheory.ChainPts.SysB.RingRes.omegaMap_polBC_hodgeTate (pol : GG ≅ GG.dual) (skew : GG.bidual.hom ≫ dualHom GG GG.dual pol.hom = -pol.hom)
    (R : Type) [CommRing R] [Algebra A R] (t : GG.Tate) :
    omegaMap _ _ (polBC pol R) (hodgeTate _ (bcTate R t)) = -dlog _ (bcChar R (tateMap _ _ A pol.hom t)) := by sorry
