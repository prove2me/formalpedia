-- Prove2me | Theorems.hex_3a.hex_9f.Thm_GlobalTheory_HeightCounting_HeckeLat_eqL_rational
-- name    : GlobalTheory.HeightCounting.HeckeLat.eqL_rational
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:33.761606+00:00
-- url     : https://prove2.me/theorems/3a9faddc-2991-5bda-9d22-e2a4f9b88ee2
-- title:
--   Hecke Lat: eq L rational
-- statement:
--   The Hecke Lat construction uses the eq L rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L336-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L336-L355

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat

theorem GlobalTheory.HeightCounting.HeckeLat.eqL_rational (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (W0 : AddSubgroup (S.WL j)) (hW : ∀ w : ↥(WKr D S j), (w : S.WL j) ∈ W0)
    (hc : ∀ (c : ↥D.LL0), ∀ x ∈ W0, (c : D.what₂.LL) • x ∈ W0) (a : Option ↥(Formalism.IndefR.NX.U D.nd)) (w : ↥(WKr D S j)) :
    eqL D S In.θ j a w ∈ W0 := by sorry
