-- Prove2me | Theorems.hex_2a.hex_ae.Thm_GlobalTheory_TrueGeo_BddFin_nrmFin_pow
-- name    : GlobalTheory.TrueGeo.BddFin.nrmFin_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:47:11.60085+00:00
-- url     : https://prove2.me/theorems/2aaee8f6-984c-53c7-afd0-193811ae359d
-- title:
--   Bdd Fin: nrm Fin pow
-- statement:
--   The Bdd Fin construction uses the nrm Fin pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L93-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L93-L112

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.BddFin.nrmFin_pow {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn} (hf : f ∈ A.secs τ)
    {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) {g : Y.Fnˣ} (hg : (k • A.D).IsEqn (below y.1) g) {c : ℝ}
    (hl : k * A.lg v e y =
      Real.log (e.w (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ k * g : Y.Fnˣ) : Y.Fn))) - c) :
    A.nrmFin v τ f e y ^ (A.n * k) =
      e.w (valAt y.1 ((f ^ (A.n : ℕ)) ^ k * g ^ τ)) * Real.exp (-(τ * c)) := by sorry
