-- Prove2me | solution 1 for GlobalTheory.PerQ.RowIntModel.span_rowVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:40:41.047755+00:00
-- url     : https://prove2.me/submissions/86169c91-fd71-4935-82ce-1fb6db86662d

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Theorems.hex_51.hex_63.Thm_GlobalTheory_PerQ_RowIntModel_rowVal_rowEmbAt
import Theorems.hex_3c.hex_c0.Thm_GlobalTheory_PerQ_RowIntModel_eq_top_of_rowEmb_mem
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.RowIntModel
open GlobalTheory.PerQ
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.RowIntModel
theorem _root_.solution (a) (hd : Disjoint (B.primes X).vGs (QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K))) (hX : B.fields.Ok) (u) :
    Submodule.span ℂ {G : (I.per l u a).Mt | RowVal I l u a G} = ⊤ :=
    eq_top_of_rowEmb_mem (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps (I := I.chIn u a) (I.perIn u a).b0 (I.perIn u a).til (I.perIn u a).ext (I.perIn u a).tz hd B.embLL hX (Submodule.span ℂ {G : (I.per l u a).Mt | RowVal I l u a G}) fun z hz => (Submodule.subset_span (rowVal_rowEmbAt I l u a hd z hz) : rowEmbAt I l u a hd z ∈ Submodule.span ℂ {G : (I.per l u a).Mt | RowVal I l u a G})
end GlobalTheory.PerQ.RowIntModel
