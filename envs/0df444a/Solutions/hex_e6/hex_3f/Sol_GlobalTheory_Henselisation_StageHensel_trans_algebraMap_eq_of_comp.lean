-- Prove2me | solution 1 for GlobalTheory.Henselisation.StageHensel.trans_algebraMap_eq_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:30.295123+00:00
-- url     : https://prove2.me/submissions/444296a7-9099-43e3-ac24-0a76868ae1cc

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhd
import Theorems.hex_9a.hex_2f.Thm_GlobalTheory_EtaleHensel_algHom_eq_of_residue_eq
import Theorems.hex_ae.hex_5b.Thm_GlobalTheory_UnramifiedEmbedding_algHom_eq_of_residue_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
open GlobalTheory.Henselisation.StageHensel
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.Henselisation.StageHensel
theorem _root_.solution {i j : EtNbhd R} (hij : i ≤ j) (φ : i.A →ₐ[R] j.A)
    (hφ : j.pt.comp φ = i.pt) (a : i.A) :
    EtNbhd.trans hij (algebraMap i.A i.B a) = algebraMap j.A j.B (φ a) := by
  have h1 : EtNbhd.trans hij (algebraMap i.A i.B a) = algebraMap j.A j.B (hij.choose a) :=
    Localization.localRingHom_to_map _ _ _ _ _
  rw [h1]
  have key : (IsScalarTower.toAlgHom R j.A j.B).comp hij.choose =
      (IsScalarTower.toAlgHom R j.A j.B).comp φ := by
    apply GlobalTheory.EtaleHensel.algHom_eq_of_residue_eq
    intro x
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub,
      IsLocalization.AtPrime.to_map_mem_maximal_iff j.B j.q]
    show _ ∈ RingHom.ker j.pt
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (congr($(hij.choose_spec) x)).trans (congr($hφ x)).symm
  exact congr($key a)
end GlobalTheory.Henselisation.StageHensel
