-- Prove2me | Theorems.hex_12.hex_0a.Thm_GlobalTheory_GrCl_IntPt_span_cols
-- name    : GlobalTheory.GrCl.IntPt.span_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:45.154798+00:00
-- url     : https://prove2.me/theorems/120ae556-d99c-56cd-b7dd-95f81bc3e115
-- title:
--   Int Pt: span cols
-- statement:
--   The Int Pt construction uses the span cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierMatrixTransfer.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierMatrixTransfer.lean#L23-L58

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_ae.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIffStatement
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_af.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierMatrixTransfer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.IntPt
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

theorem GlobalTheory.GrCl.IntPt.span_cols {n k : ℕ} (hk : k ≤ n) (a a' : Matrix (Fin n) (Fin n) R) (h2 : a' * a = 1)
    (ξ : Fin k → Fin n → K) (hξ : LinearIndependent K ξ)
    (h0 : ∀ (l : Fin k) (j : Fin n), k ≤ (j : ℕ) → ∑ i, algebraMap R K (a j i) * ξ l i = 0) :
    LinearIndependent K (fun (l : Fin k) => algebraMap R K ∘ fun i => a' i (Fin.castLE hk l)) ∧
      Submodule.span K (Set.range fun (l : Fin k) => algebraMap R K ∘ fun i => a' i (Fin.castLE hk l)) =
        Submodule.span K (Set.range ξ) := by sorry
