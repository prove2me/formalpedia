-- Prove2me | Theorems.hex_21.hex_ef.Thm_GlobalTheory_T_complex_typePlaceCharacter_eq_superdiag_addChar_mul_lowerDet
-- name    : GlobalTheory.T.complex_typePlaceCharacter_eq_superdiag_addChar_mul_lowerDet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:32:56.132285+00:00
-- url     : https://prove2.me/theorems/21ef2ca4-5421-595c-9ed5-d6c3f4febe6d
-- title:
--   T: complex type Place Character eq superdiag add Char mul lower Det
-- statement:
--   The T construction uses the complex type Place Character eq superdiag add Char mul lower Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComplexTypePlaceCharacterEqSuperdiagAddCharMulLo.lean#L133-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComplexTypePlaceCharacterEqSuperdiagAddCharMulLo.lean#L133-L185

import Mathlib
import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexTypePlaceCharacterEqSuperdiagAddCharMulLo
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)

theorem GlobalTheory.T.complex_typePlaceCharacter_eq_superdiag_addChar_mul_lowerDet : ∀ (D : D7) (X : NExpTied D) (i : D.ntw.Tw) (k : ℕ) (b : Bool) (kv0 : Σ kk : Fin 2, D.nd.PlG kk)
    (s : SplitPlace D.host.E) (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv0.1))
    (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ),
    (∀ (u : G0g D.nd) (hu : u ∈ D.nexp.U) (hu' : u ∈ Formalism.IndefR.NX.U D.nd),
      ((D.nexp.psiU i b ⟨u, hu⟩ : (FractionRing (D.ntw.O i))ˣ) : FractionRing (D.ntw.O i)) =
        GlobalTheory.SeriesTie.sideEmb D.ntw i b ((psiUOf D.nd (NX.xiRed D) θ ⟨u, hu'⟩ : (↥D.LL0)ˣ) : ↥D.LL0)) →
    ∀ (τ : (ZMod (D.host.g kv0.1))ˣ →* (FractionRing (D.ntw.O i))ˣ) (τ' : (ZMod (D.host.g kv0.1))ˣ →* (↥D.LL0)ˣ),
    (∀ x, ((τ x : (FractionRing (D.ntw.O i))ˣ) : FractionRing (D.ntw.O i)) = GlobalTheory.SeriesTie.sideEmb D.ntw i b ((τ' x : (↥D.LL0)ˣ) : ↥D.LL0)) →
    ∀ (e : NX.Kk D i k →+* ℂ), SideRead i b k e →
    ∀ (ψ₀ : AddChar (s.v.adicCompletion (maximalRealSubfield D.host.E)) ℂ),
    (2 ≤ D.R.r → ∀ y : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E),
      ψ₀ (y : s.v.adicCompletion (maximalRealSubfield D.host.E)) =
        embLL0 D ((θ kv0.1 (Multiplicative.ofAdd (NX.xiRed D kv0 * red y)) : (↥D.LL0)ˣ) : ↥D.LL0)) →
    ∀ (ξ : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ →* ℂˣ),
    (∀ (y : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E)) (hy : IsUnit (red y))
      (uu : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ), (uu : s.v.adicCompletion (maximalRealSubfield D.host.E)) = y →
        ((ξ uu : ℂˣ) : ℂ) = embLL0 D ((τ' hy.unit : (↥D.LL0)ˣ) : ↥D.LL0)) →
    ∀ (x : GL (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E))), NG.UniRT s D.R.r x →
    ∀ uu : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ,
      (uu : s.v.adicCompletion (maximalRealSubfield D.host.E)) = NG.detDD s D.R.r x →
      e (NX.gVal D i k b kv0 s red τ (x : Matrix (Fin D.R.nV) (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E)))) =
        ψ₀ (NG.supDiag s D.R.r x) * ((ξ uu : ℂˣ) : ℂ) := by sorry
