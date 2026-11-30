-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exact_leviJacquetMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:10.974474+00:00
-- url     : https://prove2.me/submissions/a80c1096-17cb-4e7d-b5e8-662edf266ab9

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Theorems.hex_7a.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_leviUnipotent
import Theorems.hex_2b.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_comp_subtype
import Theorems.hex_e3.hex_54.Thm_GroundTheory_Automorphic_exact_coinvariantsMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}
variable {U U' U'' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup U''] [Module ℂ U''] {σ : Representation ℂ (levi F n β) U}
  {σ' : Representation ℂ (levi F n β) U'} {σ'' : Representation ℂ (levi F n β) U''}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (hσ' : IsSmooth σ') (hσ'' : IsSmooth σ'')
    (f : Representation.IntertwiningMap σ σ') (g : Representation.IntertwiningMap σ' σ'')
    (hfg : Function.Exact f g) :
    Function.Exact (leviJacquetMap h f) (leviJacquetMap h g) :=
  exact_coinvariantsMap exists_compactOpen_leviUnipotent
    (isSmooth_comp_subtype hσ' _) (isSmooth_comp_subtype hσ'' _)
    (restrictLeviUnipotent γ f) (restrictLeviUnipotent γ g) hfg
end GroundTheory.Automorphic.Parabolic
