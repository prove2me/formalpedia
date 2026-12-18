-- Prove2me | Theorems.hex_28.hex_29.Thm_GlobalTheory_UPel_HT_Gen_HeckeGen_exists_join_isog
-- name    : GlobalTheory.UPel.HT.Gen.HeckeGen.exists_join_isog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:28:35.54548+00:00
-- url     : https://prove2.me/theorems/2829d68a-6238-57c2-b9fb-247e53bb8f64
-- title:
--   Hecke Gen: exists join isog
-- statement:
--   The Hecke Gen construction uses the exists join isog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L180-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L180-L261

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_DualCon_Fam_ev
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem GlobalTheory.UPel.HT.Gen.HeckeGen.exists_join_isog {κ : Type} [Field κ] {Q Q' : Type} [CommGroup Q] [Group Q'] (act : D.O → Q → Q)
    (act' : D.O → Q' → Q') (e : ℕ → Q → Q → κˣ → Prop) (e' : ℕ → Q' → Q' → κˣ → Prop)
    (hact : ∀ c a b, act c (a * b) = act c a * act c b)
    (E1 : ∀ n, 0 < n → ∀ t t', t ^ n = 1 → t' ^ n = 1 → ∃ z, e n t t' z)
    (E2 : ∀ n t t' z z', e n t t' z → e n t t' z' → z = z')
    (E3 : ∀ n j t t' z, e n t t' z → e (n * j) t t' (z ^ j))
    (E4 : ∀ n j t t' z, e n (t ^ j) (t' ^ j) z → e (n * j ^ 2) t t' z)
    (c k m : ℕ) (hc : c.Coprime p) (hk : k.Coprime p) (hm : m * c = k ^ 2) (Ψ : Q →* Q')
    (hsurj : Function.Surjective Ψ) (hker : ∀ t, Ψ t = 1 → t ^ k = 1) (hΨ : ∀ b t, Ψ (act b t) = act' b (Ψ t))
    (E5 : ∀ n t t' z, e' n (Ψ t) (Ψ t') z → e (n * m) t t' z)
    (I : TateIsoO D κ Q act e) (I' : GTateIso D.toG κ Q' act' e') :
    ∃ J : GTateIso D.toG κ Q act e, ∀ n, 0 < n → n.Coprime p → ∀ y, J.ev n y = I.ev n y := by sorry
