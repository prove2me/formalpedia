-- Prove2me | Theorems.hex_33.hex_0f.Thm_GlobalTheory_GrCl_CellLin_enum_init
-- name    : GlobalTheory.GrCl.CellLin.enum_init
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:57:49.174268+00:00
-- url     : https://prove2.me/theorems/330fc162-3caf-589b-b3cb-1de44a20a2f2
-- title:
--   Cell Lin: enum init
-- statement:
--   The Cell Lin construction uses the enum init property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinateLinearRelation.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinateLinearRelation.lean#L121-L141

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinateLinearRelation
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.FlagEmb (plN plk lform LeftInv plE)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.CellLin
variable {R : Type} [CommRing R] {m a k b N : ℕ}

theorem GlobalTheory.GrCl.CellLin.enum_init (hk : k ≤ m) (hak : a ≤ k) (f : Fin k → Fin m) (hf : StrictMono f)
    (h : ∀ i : Fin m, (i : ℕ) < a → i ∈ Set.range f) (n : ℕ) : ∀ (hn : n < k), n < a → (f ⟨n, hn⟩ : ℕ) = n := by sorry
