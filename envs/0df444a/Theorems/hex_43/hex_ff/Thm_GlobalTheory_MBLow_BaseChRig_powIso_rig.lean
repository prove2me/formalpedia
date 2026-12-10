-- Prove2me | Theorems.hex_43.hex_ff.Thm_GlobalTheory_MBLow_BaseChRig_powIso_rig
-- name    : GlobalTheory.MBLow.BaseChRig.powIso_rig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:40:18.912591+00:00
-- url     : https://prove2.me/theorems/43ffb072-2c4c-50f4-9b37-684df009f0f0
-- title:
--   Base Ch Rig: pow Iso rig
-- statement:
--   The Base Ch Rig construction uses the pow Iso rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRPowIso.lean#L86-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRPowIso.lean#L86-L112

import Mathlib
import Definitions.hex_3d.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtAlong
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPrj
import Definitions.hex_5e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRPowIso
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.BaseChRig

theorem GlobalTheory.MBLow.BaseChRig.powIso_rig : ∀ (K K' : Type) [Field K] [Field K'] (f : K →+* K') (x : KeyIn K) (n : ℕ) (i : x.P.L.ι) (i' : (GlobalTheory.MBLow.BaseCh.key x f).P.L.ι), ⊤ ≤ (eSec x.P.A) ⁻¹ᵁ x.P.L.U i → ⊤ ≤ (eSec (GlobalTheory.MBLow.BaseCh.key x f).P.A) ⁻¹ᵁ (GlobalTheory.MBLow.BaseCh.key x f).P.L.U i' → valR (X := (GlobalTheory.MBLow.BaseCh.key x f).P.A.left) (eSec (GlobalTheory.MBLow.BaseCh.key x f).P.A) _ ((GlobalTheory.MBLow.BaseCh.powIso x.P.L (GlobalTheory.MBLow.BaseCh.prj x f) n).s (fun _ => i', fun _ _ => i)).val * f (valR (X := Sp K) (𝟙 _) _ (x.rig.s fun _ => i).val) ^ n = valR (X := Sp K') (𝟙 _) _ ((GlobalTheory.MBLow.BaseCh.key x f).rig.s fun _ => i').val ^ n := by sorry
