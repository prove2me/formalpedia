-- Prove2me | Theorems.hex_33.hex_44.Thm_GlobalTheory_FinAdIdent_link_of_isLatIsom
-- name    : GlobalTheory.FinAdIdent.link_of_isLatIsom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:33.260388+00:00
-- url     : https://prove2.me/theorems/3344fc36-12ad-54a7-a42e-faa1af3bbd39
-- title:
--   Fin Ad Ident: link of is Lat Isom
-- statement:
--   The Fin Ad Ident construction uses the link of is Lat Isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAdelicIdentification.lean#L88-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAdelicIdentification.lean#L88-L122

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
import Definitions.hex_4e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicIdentification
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
open GlobalTheory.HeckeTrans
set_option maxHeartbeats 800000

theorem GlobalTheory.FinAdIdent.link_of_isLatIsom {V V' : HSp D} (h : V.rank = V'.rank)
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)}
    {β : GL (Fin V.rank) (EAf D)} {β' : GL (Fin V'.rank) (EAf D)} {N N' : ℕ}
    (hβ : IsSDFrame V β Λ N) (hβ' : IsSDFrame V' β' Λ' N') {j : Matrix (Fin V'.rank) (Fin V.rank) (EAf D)}
    {j' : Matrix (Fin V.rank) (Fin V'.rank) (EAf D)} (hj : IsLatIsom V V' Λ Λ' j) (h1 : mmul j j' = 1) (h2 : mmul j' j = 1)
    {φ : GfC V ≃ₜ* GfC V'} (hφ : IsConjBy V V' j φ) :
    Link V V' (N * N') φ.toMulEquiv (j.map (unswap D)) (j'.map (unswap D)) := by sorry
