-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.rel_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:18.057013+00:00
-- url     : https://prove2.me/submissions/7db15e63-d07f-4df1-a91e-c36a449b3515

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {X X' : Scheme.{0}} {H : LB X} {H' : LB X'} {β : X' ⟶ X}
    {w : LB.Iso H' (H.pull β)} {s : H.Sec} {s' : H'.Sec} (h : SecMaps w s' (Cartier.secPull s β)) :
    GlobalTheory.Degen.FormalEmb.Rel β w s s' := by
  intro z k k' hk hk'
  have hm : z ∈ (H.pull β).U (fun _ => k) ⊓ H'.U k' := ⟨mem_pull.2 hk, hk'⟩
  have hm' : z ∈ (H.pull β).U (fun _ => k) := hm.1
  have e := congrArg (gs (𝟙 X') z _) (h ((fun _ => k), k'))
  have e1 : gs (𝟙 X') z _ (resG X' (inf_le_left : (H.pull β).U (fun _ => k) ⊓ H'.U k' ≤ _)
      ((Cartier.secPull s β).f (fun _ => k))) = gs β z _ (s.f k) := by
    refine (gs_res _ z _ hm _).trans ((gs_res _ z _ hm' _).trans ?_)
    rw [gs_pull (𝟙 X') β z _ hk, Category.id_comp]
  rw [e1] at e
  refine e.trans ?_
  rw [gs_mul _ z _ hm, gs_res _ z _ hm, gs_unit _ z _ hm]
  rfl
end GlobalTheory.CompanionTheory.FormalAlg
