-- Prove2me | Theorems.hex_03.hex_0c.Thm_GlobalTheory_LeviIntegral_exists_mem_stabLoc_mul_frame
-- name    : GlobalTheory.LeviIntegral.exists_mem_stabLoc_mul_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:18:10.862044+00:00
-- url     : https://prove2.me/theorems/030cbde0-e035-5d1b-aac7-c43dfdd39163
-- title:
--   Levi Integral: exists mem stab Loc mul frame
-- statement:
--   The Levi Integral construction uses the exists mem stab Loc mul frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L279-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L279-L343

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExists
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviIntegral
open scoped Matrix TensorProduct
open Formalism.UG (cT hform)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (sigR inclR JR hR HR HA)
open GlobalTheory.TruncKer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem GlobalTheory.LeviIntegral.exists_mem_stabLoc_mul_frame (hc : CMData F E) {V : HSpace E} (Φ : WittFrame V)
    (L : Submodule (𝓞 E) (Fin V.rank → E)) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hsd : GlobalTheory.AdelicU.IsSelfDualAt hc.sig V.gram L v)
    (he : ∀ i, V.frame.equivFun (Φ.e i) ∈ L) (hf : ∀ i, V.frame.equivFun (Φ.f i) ∈ L)
    (α : GL (Fin (wittIndex V)) (Fv F v ⊗[F] E)) (hα : ∀ i j, α.1 i j ∈ intLoc F E v)
    (hα' : ∀ i j, (α⁻¹).1 i j ∈ intLoc F E v) :
    ∃ m : GlobalTheory.AdelicU.GLoc hc.sig V.gram v, m ∈ GlobalTheory.AdelicU.stabLoc hc.sig V.gram L v ∧
      (HA.mat (F := F) (Fv F v) hc.sig V.gram m).1 * frameMat (F := F) V (Fv F v) Φ.e =
        frameMat (F := F) V (Fv F v) Φ.e * α.1 := by sorry
