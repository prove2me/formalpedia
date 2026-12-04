-- Prove2me | Theorems.hex_1f.hex_ac.Thm_GlobalTheory_EtaConjLocal_mk_unif
-- name    : GlobalTheory.EtaConjLocal.mk_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:43:32.571521+00:00
-- url     : https://prove2.me/theorems/1facd7e5-c6fd-51e8-9e68-79f5cb927754
-- title:
--   Eta Conj Local: mk unif
-- statement:
--   The Eta Conj Local construction uses the mk unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaAtOfIsEtaConj.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaAtOfIsEtaConj.lean#L26-L31

import Mathlib
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilGramSignature
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateLiftSL
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open Formalism.L2.JoinChr
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EtaConjLocal
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.EtaConjLocal.mk_unif : FinitePlace.mk P ((Formalism.L2.Host.unif P : Eˣ) : E) = ((Ideal.absNorm P.asIdeal : ℕ) : ℝ)⁻¹ := by sorry
