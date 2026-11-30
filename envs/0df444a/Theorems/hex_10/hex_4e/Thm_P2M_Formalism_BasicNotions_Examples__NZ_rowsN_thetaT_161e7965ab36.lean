-- Prove2me | Theorems.hex_10.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowsN_thetaT_161e7965ab36
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rowsN_thetaT_161e7965ab36
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:59:36.796799+00:00
-- url     : https://prove2.me/theorems/104e09a0-776b-4d77-9539-1ae33249bcba
-- title:
--   P2 M Formalism Basic Notions Examples  NZ rows N theta T 161e7965ab36: P2 M Formalism Basic Notions Examples  NZ rows N theta T 161e7965ab36
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ rows N theta T 161e7965ab36 construction uses the P2 M Formalism Basic Notions Examples  NZ rows N theta T 161e7965ab36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L138-L139

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] {embLL : LL →+* ℂ} {P : Rows.Places LL}
  {Tau : Type} [Fintype Tau] {hTau : Fintype.card Tau = R.f} {Dst : ℝ}
  {sha : ℕ → ℕ → ℚ} {hsha : ∀ l e, 0 ≤ sha l e} {cg : ℕ} {hcg : 0 < cg}
  {kb : ∀ j, Tau → Fin (R.sigW j).1 → ℤ} {ks : ∀ j, Tau → Fin (R.sigW j).2 → ℤ}
  {tw : P.Pl → Bool} {htw : ∀ w, tw (P.conj w) = tw w}
  {Word : Type} {cI : Word → Type} [∀ u, Fintype (cI u)] {d Dall d0 : ℕ} {hd : d ≤ Dall}
  {FT : Type} [Fintype FT] [DecidableEq FT] {ft : Fin d → FT} {ft0 : Fin d0 → FT}
  {per : ∀ u : Word, Bool → EuclideanSpace ℂ (cI u) → En d → ℂ}
  {eta : ℕ → P.Pl → ℚ} {heta : ∀ j w, 0 ≤ eta j w}
local notation "RN" => (rowsN (R := R) LL embLL P Tau hTau Dst sha hsha cg hcg kb ks tw htw Word cI d Dall d0 hd FT ft ft0
  per eta heta)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rowsN_thetaT_161e7965ab36 (μ : Bool) (j : ℕ) : (RN).thetaT μ j = (LinearMap.id : En d0 →ₗ[ℂ] En d0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rowsN_thetaT» := P2M_Formalism_BasicNotions_Examples__NZ_rowsN_thetaT_161e7965ab36
