-- Prove2me | Theorems.hex_22.hex_20.Thm_P2M_GlobalTheory_BaseChangeConj_charpoly_eq_of_dense__7f59863ab131
-- name    : P2M_GlobalTheory_BaseChangeConj_charpoly_eq_of_dense__7f59863ab131
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:08:40.665441+00:00
-- url     : https://prove2.me/theorems/2220d3a3-8a98-5ddd-b0ec-95fa69710bda
-- title:
--   P2 M Global Theory Base Change Conj charpoly eq of dense  7f59863ab131: P2 M Global Theory Base Change Conj charpoly eq of dense  7f59863ab131
-- statement:
--   The P2 M Global Theory Base Change Conj charpoly eq of dense  7f59863ab131 construction uses the P2 M Global Theory Base Change Conj charpoly eq of dense  7f59863ab131 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepUniqueBaseChange.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepUniqueBaseChange.lean#L11-L30

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.BaseChangeConj
open Formalism.MainNotions.SumRepresentations Polynomial

theorem P2M_GlobalTheory_BaseChangeConj_charpoly_eq_of_dense__7f59863ab131 {Γ : Type} [Group Γ] [TopologicalSpace Γ] {k : Type} [Field k]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [Infinite k] {a : ℕ} (ρ₁ ρ₂ : Γ →* GL (Fin a) k)
    (h1 : Continuous fun g => ((ρ₁ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k))
    (h2 : Continuous fun g => ((ρ₂ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k))
    (S : Set Γ) (hS : closure S = Set.univ)
    (hE : ∀ g ∈ S, ((ρ₁ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k).charpoly =
      ((ρ₂ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k).charpoly) (g : Γ) :
    ((ρ₁ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k).charpoly =
      ((ρ₂ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k).charpoly := by sorry

alias «GlobalTheory».«BaseChangeConj».«charpoly_eq_of_dense'» := P2M_GlobalTheory_BaseChangeConj_charpoly_eq_of_dense__7f59863ab131
