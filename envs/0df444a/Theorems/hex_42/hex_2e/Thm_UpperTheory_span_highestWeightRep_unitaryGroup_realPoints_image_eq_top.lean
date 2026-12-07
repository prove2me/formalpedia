-- Prove2me | Theorems.hex_42.hex_2e.Thm_UpperTheory_span_highestWeightRep_unitaryGroup_realPoints_image_eq_top
-- name    : UpperTheory.span_highestWeightRep_unitaryGroup_realPoints_image_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:09.01756+00:00
-- url     : https://prove2.me/theorems/422eee93-4423-5023-94c3-5f55b8ea9018
-- title:
--   Upper Theory: span highest Weight Rep unitary Group real Points image eq top
-- statement:
--   The Upper Theory construction uses the span highest Weight Rep unitary Group real Points image eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SpanHighestWeightRepUnitaryGroupRealPointsImageE.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SpanHighestWeightRepUnitaryGroupRealPointsImageE.lean#L38-L49

import Mathlib
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_5b.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_SpanHighestWeightRepUnitaryGroupRealPointsImageE
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU

theorem UpperTheory.span_highestWeightRep_unitaryGroup_realPoints_image_eq_top :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ι : Type) [Fintype ι] (emb : ι → (E →+* ℂ)), Function.Injective (fun τ => InfinitePlace.mk (emb τ)) →
        ∀ (lam : ι → DomWeight n) [Nontrivial (Formalism.L2.DIV.VV ℂ lam)],
        Submodule.span ℂ (Set.range ((Formalism.L2.DIV.rhoK (K := ℂ) lam).comp
          ((MonoidHom.pi fun τ => cEmb (E := E) (n := n) (emb τ)).comp (infU E n).subtype))) = ⊤ := by sorry
