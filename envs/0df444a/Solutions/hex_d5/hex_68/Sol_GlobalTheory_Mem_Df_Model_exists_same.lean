-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.exists_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:50.517115+00:00
-- url     : https://prove2.me/submissions/6070056e-dbce-41ac-8afb-cc2e7d4653c0

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_1d.hex_b2.Thm_GlobalTheory_Mem_Col2_mtEquiv_apply
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) :
    ∃ g : MtCx I a ≃ₗ[ℂ] (I.perIn u a).Mt B.fields.emb B.embLL, ∀ F p, (g F).1 () p = F.1 (toRow I.sel (I.tup a) p.1.1) := by
  have hd : Disjoint (B.primes X).vGs (I.Q a) := (LevTwist.levOk_twists B X I h).2.1.mono_right (I.Q_subset_SQ a)
  have g := mtEquiv_apply (X := B.fields) (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.Ps u (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ _ => 0) B.embLL hd
  exact ⟨_, g⟩
end GlobalTheory.Mem.Df.Model
