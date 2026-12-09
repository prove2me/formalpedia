-- Prove2me | Theorems.hex_10.hex_95.Thm_Formalism_L2_Col_fi_iff_FiC
-- name    : Formalism.L2.Col.fi_iff_FiC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:46:34.050033+00:00
-- url     : https://prove2.me/theorems/1095c539-c6fb-5503-9043-119cd7b81f60
-- title:
--   Col: fi iff Fi C
-- statement:
--   The Col construction uses the fi iff Fi C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L239-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L239-L255

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
variable {L}

theorem Formalism.L2.Col.fi_iff_FiC (hOk : (formGSD (roundPk X lam Lf) Λ).Ok) (hS : DecoPtSurj hc n ST SG) (hL : IsLevOf hc σ₀ Λ L (ST := ST))
    (φ : (formGSD (roundPk X lam Lf) Λ).Cl → FrS X σ₀ n → ℂ) :
    φ ∈ (roundEv σ₀ hσ lam Lf Λ).Fi ↔
      φ ∈ FiC L (embAt σ₀ X.emb) lam
        (fun c => ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c)) := by sorry
