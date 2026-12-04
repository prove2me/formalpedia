-- Prove2me | Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_qbChr_rat
-- name    : Formalism.L2.Col.qbChr_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:53:07.958783+00:00
-- url     : https://prove2.me/theorems/0fedf0b0-95eb-54d7-9fb7-c894108f1ff4
-- title:
--   Col: qb Chr rat
-- statement:
--   The Col construction uses the qb Chr rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLevU.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLevU.lean#L168-L170

import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
import Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
  {v : HeightOneSpectrum (𝓞 F)} (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (φ : E →+* v.adicCompletion F)
  (hint : ∀ r : 𝓞 E, Valued.v (φ (algebraMap (𝓞 E) E r)) ≤ 1)
  (hPv : ∀ r : 𝓞 E, Valued.v (φ (algebraMap (𝓞 E) E r)) < 1 ↔ r ∈ P.asIdeal)
local notation "Kv" => v.adicCompletion F
variable (Θ : LevI E K n P) (cm : v.adicCompletion F)
variable {N : ℕ} (d : E) (hd : d ≠ 0) (hdN : P.valuation E d ≤ WithZero.exp (-(N : ℤ)))
variable (hΘ : ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) → ∃ h : g ∈ Θ.H, Θ.lam ⟨g, h⟩ = 1)

theorem Formalism.L2.Col.qbChr_rat (g : ↥(GLint E n P)) (hg : g ∈ Θ.H) (h : qbIota P φ g ∈ qbU P φ hint hPv Θ (φ d)) :
    qbChr P φ hint hPv Θ d hd hdN hΘ ⟨_, h⟩ = Θ.lam ⟨g, hg⟩ := by sorry
