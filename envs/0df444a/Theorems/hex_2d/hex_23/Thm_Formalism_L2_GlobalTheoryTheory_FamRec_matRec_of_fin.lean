-- Prove2me | Theorems.hex_2d.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_matRec_of_fin
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.matRec_of_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:42.97575+00:00
-- url     : https://prove2.me/theorems/2d237656-4cbb-59a2-8eae-2570fa7f11b8
-- title:
--   Fam Rec: mat Rec of fin
-- statement:
--   The Fam Rec construction uses the mat Rec of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L503-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L503-L545

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

theorem Formalism.L2.GlobalTheoryTheory.FamRec.matRec_of_fin (D : D7) (η0 η1 e0 : ℝ) (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Ball : ∀ u, Matrix (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) (D.div.Nu u).ι ℂ) (γ : D.what₂.Word → ℝ)
    (Bf : ∀ u, Matrix (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) (Fin (D.duS u)) ℂ)
    (Vr : ∀ u, Matrix (Fin (D.duS u)) (D.div.Nu u).ι ℂ)
    (h : (∀ u, IsUnit (Y u).det) ∧ IsUnit Y'.det ∧
      (∀ u (k : D.div.RR.ι) (j : (D.div.Nu u).ι), Ball u (Sum.inl k) j =
        (Y'⁻¹ * (LinearMap.toMatrix (D.div.Nu u).b D.div.RR.dualB (D.div.Bk u)).map v.embedding * Y u) k j) ∧
      (∀ u, 0 < γ u) ∧ (∀ u, Ball u = Bf u * Vr u) ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
      (∀ u u', u ≠ u' → HilbertSchmidtNormSquare.hsSq (MatrixLatticeEstimates.KpG Bf γ u u') ≤
        (1 + η0) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar) ∧
      (∀ u, HilbertSchmidtNormSquare.hsSq (MatrixLatticeEstimates.KdG Bf γ u - 1) ≤ e0 * (D.duS u : ℝ))) :
    ∃ A : Mx D, A.η0 = η0 ∧ A.η1 = η1 ∧ A.e0 = e0 ∧ MatRec A := by sorry
