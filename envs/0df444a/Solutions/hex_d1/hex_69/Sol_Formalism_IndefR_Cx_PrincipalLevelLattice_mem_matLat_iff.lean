-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.mem_matLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:49.080412+00:00
-- url     : https://prove2.me/submissions/14c5f812-132a-49db-aee6-e7c229120d59

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_6d.hex_ba.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEEx_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (hr : X.RATmu cr b) (t : Bs.Tup) (y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    y ∈ matLat (X.rowMat cr b t) ((lv (fc X.zs) b).abelian₂ t) ↔
      jEEx X cr b Bs.v0.embedding y ∈ (fun z => X.iC cr b t (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ t) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (X.key_row cr b h2 hr t z).symm⟩
  · rintro ⟨z, hz, hzy⟩
    refine ⟨z, hz, jEEx_injective X cr b h2 Bs.v0.embedding ?_⟩
    show X.iC cr b Bs.μ0 (cpt Bs.v0.embedding ((X.rowMat cr b t).mulVec z)) = jEEx X cr b Bs.v0.embedding y
    rw [X.key_row cr b h2 hr t z]
    exact hzy
end Formalism.IndefR.Cx.PrincipalLevelLattice
