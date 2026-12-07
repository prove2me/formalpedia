-- Prove2me | Theorems.hex_2b.hex_b2.Thm_GlobalTheory_TwistPull_exists_res_pull
-- name    : GlobalTheory.TwistPull.exists_res_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:20:25.082602+00:00
-- url     : https://prove2.me/theorems/2bb2aba4-02e5-58f8-831c-faa26641f6bb
-- title:
--   Twist Pull: exists res pull
-- statement:
--   The Twist Pull construction uses the exists res pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArtinPullbackIsGoodTwistOfAnticyclotomicTame.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArtinPullbackIsGoodTwistOfAnticyclotomicTame.lean#L91-L101

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsResOfTameAt
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharUnramifiedOutsideOfLPowerGaloisCharStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinPullbackIsGoodTwistOfAnticyclotomicTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open GlobalTheory GlobalTheory.TwistPull
variable {D : D7} {Ω : Type} [Field Ω] [Algebra D.host.E Ω]

theorem GlobalTheory.TwistPull.exists_res_pull {a : Recip D Ω} (ha : a.Good) {r : G D.host.E Ω →* ℂˣ}
    (hr : IsOpen (r.ker : Set (G D.host.E Ω))) {l n : ℕ} (hl : l.Prime) (hp : ∀ σ, r σ ^ (l ^ n) = 1)
    {PP : Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt (idemAt PP) PP) (hlP : ((l : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) :
    ∃ ρ : (kP PP)ˣ →* ℂˣ, ∀ x : (AE D)ˣ, (1 - idemAt PP) * (x : AE D) = 1 - idemAt PP →
      ∀ (hi : toEAf D (x : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (u : (kP PP)ˣ),
        resS D.host.F PP ⟨_, hi⟩ = u → a.pull r x = ρ u := by sorry
