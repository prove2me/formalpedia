-- Prove2me | Theorems.hex_44.hex_3a.Thm_GlobalTheory_ChainPts_FrobSec_univ_of
-- name    : GlobalTheory.ChainPts.FrobSec.univ_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:26:19.266487+00:00
-- url     : https://prove2.me/theorems/443acf41-3726-5470-912b-48f37e276a76
-- title:
--   Frob Sec: univ of
-- statement:
--   The Frob Sec construction uses the univ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobLinSig.lean#L43-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobLinSig.lean#L43-L76

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_14.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrobSec
variable {A T M N : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module T N]

theorem GlobalTheory.ChainPts.FrobSec.univ_of [Module A N] (p q : ℕ) (ι : A →+* T) (hι : Function.Surjective ι)
    (hker : RingHom.ker ι = Ideal.span {(p : A)}) (hN : ∀ (a : A) (n : N), a • n = ι a • n) (σ : M →+ N)
    (hσ : ∀ (a : A) (x : M), σ (a • x) = ι (a ^ q) • σ x) (hsp : Submodule.span T (Set.range σ) = ⊤)
    (hU : ∀ (P : Type) [AddCommGroup P] [Module T P] (τ : M →+ P),
      (∀ (a : A) (x : M), τ (a • x) = ι (a ^ q) • τ x) → ∃ g : N →ₗ[T] P, ∀ x, g (σ x) = τ x) :
    GlobalTheory.RingChain.FrobLin.Univ A p q σ := by sorry
