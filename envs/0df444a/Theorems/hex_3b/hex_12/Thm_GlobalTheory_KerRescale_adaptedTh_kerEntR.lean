-- Prove2me | Theorems.hex_3b.hex_12.Thm_GlobalTheory_KerRescale_adaptedTh_kerEntR
-- name    : GlobalTheory.KerRescale.adaptedTh_kerEntR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:44.171806+00:00
-- url     : https://prove2.me/theorems/3b124f92-293c-5a53-8573-f2efd4e0a71b
-- title:
--   Ker Rescale: adapted Th ker Ent R
-- statement:
--   The Ker Rescale construction uses the adapted Th ker Ent R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdOfMemSupport.lean#L183-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdOfMemSupport.lean#L183-L197

import Mathlib
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_24.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdOfMemSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerRescale
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G Formalism.L2.Ker Classical
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D) {Dx : DivX D} {Tw : TwForms D}
  (a : ∀ w : D.what₂.places.Pl, D.what₂.Word → D.what₂.Tup → D.what₂.Tau → Cw D w)

theorem GlobalTheory.KerRescale.adaptedTh_kerEntR (hU : DgenUnitAd P O) (Pm : ∀ (_ : D.what₂.places.Pl) u μ, SysFam D u μ)
    (h1 : ∀ w u μ i, i ≤ D.R.m → ∀ c τ, GL3Columns.BasR D (P.lam w) τ ((O u μ).lat i c).1 ((Pm w u μ i c τ).map (tauEmb D (P.lam w) τ)))
    (h2 : ∀ w u μ i, i ≤ D.R.m → ∀ c τ τ', SamePr (P.lam w) τ τ' → Pm w u μ i c τ' = Pm w u μ i c τ)
    (h3 : ∀ w u μ i, i ≤ D.R.m → ∀ c τ τ', ConjPr (P.lam w) τ τ' → Pm w u μ i c τ' = dualM (Pm w u μ i c τ))
    (h : KerEntHyp P O (fun u μ w i c τ => (Pm w u μ i c τ).map (tauEmb D (P.lam w) τ)) Dx Tw) :
    AdaptedTh (kerEntR P O _ (adUnit P O) (norm_adUnit P O hU) h) O := by sorry
