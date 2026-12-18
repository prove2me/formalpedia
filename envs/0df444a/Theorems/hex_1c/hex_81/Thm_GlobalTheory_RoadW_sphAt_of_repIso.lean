-- Prove2me | Theorems.hex_1c.hex_81.Thm_GlobalTheory_RoadW_sphAt_of_repIso
-- name    : GlobalTheory.RoadW.sphAt_of_repIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:40:26.628563+00:00
-- url     : https://prove2.me/theorems/1c816a43-4397-5553-8a04-1891ea726fdf
-- title:
--   Road W: sph At of rep Iso
-- statement:
--   The Road W construction uses the sph At of rep Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalCodimOneStalkDvr.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalCodimOneStalkDvr.lean#L14-L33

import Mathlib
import Definitions.hex_2c.hex_60.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_X0OfStarCondition
import Definitions.hex_99.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeakRepIso
import Definitions.hex_d7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepConjInvariant
import Definitions.hex_da.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClauseAtOfRepIso
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCodimOneStalkDvr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut
open GlobalTheory GlobalTheory.RoadW

theorem GlobalTheory.RoadW.sphAt_of_repIso {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ} (π : CuspSub E a) {r r' : G E Ω →* GL (Fin a) (Qbar l)}
    (hr : Continuous r) (hiso : UpperTheory.V.Af.RepIso r r') (c : GlobalTheory.RoadU.Sph) (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ)
    (hc : GlobalTheory.RoadU.SphAt c π ι r w B) : GlobalTheory.RoadU.SphAt c π ι r' w B := by sorry
