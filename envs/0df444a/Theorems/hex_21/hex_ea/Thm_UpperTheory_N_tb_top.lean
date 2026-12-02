-- Prove2me | Theorems.hex_21.hex_ea.Thm_UpperTheory_N_tb_top
-- name    : UpperTheory.N.tb_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:50.468369+00:00
-- url     : https://prove2.me/theorems/21eae59f-791e-507e-a34d-a4437d432eba
-- title:
--   N: tb top
-- statement:
--   The N construction uses the tb top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TbTop.lean#L17-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TbTop.lean#L17-L65

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Definitions.hex_e5.hex_93.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenLeTorsion
import Definitions.hex_b1.hex_fb.Def_Development_AutomorphicArithmetic_ResidueCharacters_TbTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem UpperTheory.N.tb_top (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (h4 : LocalSituation.Conclusion4 D HW F) (hCo : CrysOnCond D HW F)
    (hW : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
      EmbeddingTypeJumps.WachHypothesisLocal (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(OL LL))
    (N h n t e g : ℕ) (K LL : FinExt l) (hg : Good K (sN l N) LL) (hKs : Ks K (sN l N) = K.1)
    (U : Finset ℤ) (hn : U.card ≤ n) (hb : ∀ u ∈ U, -(h : ℤ) ≤ u ∧ u ≤ h) (he : e < t) (ht : t ≤ h)
    (hgl : g ≤ Nat.log l N + 1)
    (Yt Ve : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hcrys : IsCrys ((D.loc l).PD K) Yt.ρ)
    (hjmp : ∀ τ, JumpsInV ((D.loc l).PD K) Yt.ρ τ (U : Set ℤ))
    (p : Yt.V →ₗ[↥LL.1] ↥LL.1) (hp : ∀ g v, p (Yt.ρ g v) = p v)
    (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap ↥(OL LL) ↥LL.1)) (e₀ : Yt.V) (he₀ : e₀ ∈ Yt.L.T) (hpe : p e₀ = 1)
    (h1 : Module.finrank ↥LL.1 Ve.V = 1)
    (hχ : ∀ g x, Ve.ρ g x = ((algebraMap ℚ_[l] ↥LL.1 (((D.loc l).PD K).χ g : ℚ_[l]))⁻¹) ^ e • x)
    (φ : Yt.V →ₗ[↥(OL LL)] (Ve.V ⧸ Ve.L.T))
    (hφ : ∀ g, ∀ y ∈ Yt.L.T, p y = 0 → φ (Yt.ρ g y) = actD Ve.L g (φ y)) :
    ∃ c : ℕ, c + g ≤ cBL l N h n t ∧
      ((l : ↥(OL LL)) ^ c) • (fun g => φ (Yt.ρ g e₀ - e₀)) ∈ HfD ((D.loc l).PD K) Ve.L := by sorry
