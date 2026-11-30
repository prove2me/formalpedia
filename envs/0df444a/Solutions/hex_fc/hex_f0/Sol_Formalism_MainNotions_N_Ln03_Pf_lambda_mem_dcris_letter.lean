-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lambda_mem_dcris_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:59:59.461482+00:00
-- url     : https://prove2.me/submissions/d606622f-7fbe-4268-945a-77453a208b8d

import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Definitions.hex_f1.hex_45.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GaloisActionFrobeniusComm
import Theorems.hex_db.hex_e3.Thm_Formalism_MainNotions_N_Ln03_Pf_frobenius_pow_maps_letter
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (C : Coord W (baseIdOf hR) T) (c : ZMod n) (ell : ℕ) (x : C.V)
    (hx : C.t (c - (ell : ZMod n)) x ∈ W.N T) :
    ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ ell) (W.cmp T ⟨_, hx⟩) ∈
      DcrisL PD T.ρ (W.emb c) := by
  have h1 : (⟨_, hx⟩ : ↥(W.N T)) = (letE (c - (ell : ZMod n)) : LetA O n) • ⟨_, hx⟩ :=
    Subtype.ext (C.t_letter _ x).symm
  have h2 := frobenius_pow_maps_letter ell _ _ (W.cmp_letter T (c - (ell : ZMod n)) ⟨_, hx⟩)
  rw [sub_add_cancel] at h2
  rw [h1]
  exact h2
end Formalism.MainNotions.N.Ln03.Pf
