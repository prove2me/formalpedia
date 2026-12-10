-- Prove2me | Theorems.hex_48.hex_b5.Thm_Formalism_L2_Col_tam_ad
-- name    : Formalism.L2.Col.tam_ad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:10.108526+00:00
-- url     : https://prove2.me/theorems/48b570b1-542a-50bd-bb2a-7f2b5484f77b
-- title:
--   Col: tam ad
-- statement:
--   The Col construction uses the tam ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L374-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L374-L385

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)

theorem Formalism.L2.Col.tam_ad (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
    (hK : LocalLevelIsKOneAtT hc u Λ) (H : HCrd Pr n fun c => (s c).1.L) (v : HeightOneSpectrum (𝓞 X.F))
    (c c' : DecoCl n (Pr.vT u) Pr.vGs Λ.grp) (d₁ : DecoSet X.E n (Pr.vT u) Pr.vGs)
    (h : Deco.SameOff (Pr.vT u) Pr.vGs v (s c).1 d₁.1) (g₀ : UF X.E n × Λ.grp) (hg₀ : g₀ • s c' = d₁) :
    Formalism.L2.Herm.AdStep hc.sig H.J (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.U
      ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.y c).1 ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.y c').1
      (Formalism.L2.Forms.reGL H.hn.symm _ (ufGL X.E n g₀.1)) v := by sorry
