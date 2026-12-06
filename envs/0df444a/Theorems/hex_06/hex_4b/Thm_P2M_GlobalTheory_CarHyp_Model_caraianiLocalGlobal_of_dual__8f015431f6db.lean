-- Prove2me | Theorems.hex_06.hex_4b.Thm_P2M_GlobalTheory_CarHyp_Model_caraianiLocalGlobal_of_dual__8f015431f6db
-- name    : P2M_GlobalTheory_CarHyp_Model_caraianiLocalGlobal_of_dual__8f015431f6db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:45.201183+00:00
-- url     : https://prove2.me/theorems/064b2b13-b29a-5064-91cb-0b0983b2dd4c
-- title:
--   P2 M Global Theory Car Hyp Model caraiani Local Global of dual  8f015431f6db: P2 M Global Theory Car Hyp Model caraiani Local Global of dual  8f015431f6db
-- statement:
--   The P2 M Global Theory Car Hyp Model caraiani Local Global of dual  8f015431f6db construction uses the P2 M Global Theory Car Hyp Model caraiani Local Global of dual  8f015431f6db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsLocCompTrivIff.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsLocCompTrivIff.lean#L31-L44

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CarHyp GlobalTheory.CarHyp.Model
open GlobalTheory.TheRec
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ}

theorem P2M_GlobalTheory_CarHyp_Model_caraianiLocalGlobal_of_dual__8f015431f6db (hL : GlobalTheory.Published.LocalLanglandsGL) (H : GlobalTheory.Published.CaraianiLocalGlobalDual)
    (hd : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (π : CuspSub E a),
      GlobalTheory.ContraPair.DualIsConj π → GKCoh.IsCohomological π →
      ∃ π' : CuspSub E a, GlobalTheory.ContraPair.DualIsConj π' ∧ GKCoh.IsCohomological π' ∧
        ∀ w σ σ', π.IsLocComp w σ → Nonempty (σ'.ρ.Equiv (SmGL.contra σ.ρ)) → π'.IsLocComp w σ') :
    GlobalTheory.Published.CaraianiAboveLHyp := by sorry

alias «GlobalTheory».«CarHyp».«Model».«caraianiLocalGlobal_of_dual₂» := P2M_GlobalTheory_CarHyp_Model_caraianiLocalGlobal_of_dual__8f015431f6db
