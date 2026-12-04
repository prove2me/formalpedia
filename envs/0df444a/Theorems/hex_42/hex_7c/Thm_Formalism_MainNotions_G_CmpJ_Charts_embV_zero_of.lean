-- Prove2me | Theorems.hex_42.hex_7c.Thm_Formalism_MainNotions_G_CmpJ_Charts_embV_zero_of
-- name    : Formalism.MainNotions.G.CmpJ.Charts.embV_zero_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:47:27.160066+00:00
-- url     : https://prove2.me/theorems/427c150f-9b0e-5981-b6fe-8aa93b107982
-- title:
--   Charts: emb V zero of
-- statement:
--   The Charts construction uses the emb V zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpGlMemMIff.lean#L109-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpGlMemMIff.lean#L109-L125

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
attribute [instance] Charts.fin
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {G : GAtP p} {V : Type} [AddCommGroup V] [Module LL V]
open Formalism.MainNotions.G.CmpJ.Charts
variable (X : Charts σ J T f bad emb embLL G V) (e : LL →+* G.Kf) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
variable {X e pos}

theorem Formalism.MainNotions.G.CmpJ.Charts.embV_zero_of {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (x : V) (hx : X.cmpB e pos β x = 0) : X.embV β x = 0 := by sorry
