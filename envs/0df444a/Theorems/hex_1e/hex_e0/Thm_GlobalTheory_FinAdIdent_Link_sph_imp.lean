-- Prove2me | Theorems.hex_1e.hex_e0.Thm_GlobalTheory_FinAdIdent_Link_sph_imp
-- name    : GlobalTheory.FinAdIdent.Link.sph_imp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:45:18.929996+00:00
-- url     : https://prove2.me/theorems/1ee0b821-27cc-5013-95ed-8f305e9931a0
-- title:
--   Link: sph imp
-- statement:
--   The Link construction uses the sph imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OpFullImp.lean#L161-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OpFullImp.lean#L161-L176

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
open GlobalTheory.FinAdIdent.Link
variable {V V' : HSp D} {M : ℕ} {φ : GfC V ≃* GfC V'}
  {J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)}
  {J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)} (h : Link V V' M φ J J')
include h

theorem GlobalTheory.FinAdIdent.Link.sph_imp (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (M : 𝓞 D.host.F) ∈ v.asIdeal → v ∈ S) (g : GfC V)
    (hg : (g : GA D V) ∈ KsphC V S) : (φ g : GA D V') ∈ KsphC V' S := by sorry
