-- Prove2me | solution 2 for GlobalTheory.LvT.Built.Model.KerInh.kk_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:32.757815+00:00
-- url     : https://prove2.me/submissions/da4d66ec-592e-4932-a129-4dde7c3729e5

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_23.hex_d1.Thm_GlobalTheory_LvT_Built_Model_KerInh_mv_act
import Theorems.hex_b4.hex_49.Thm_GlobalTheory_LvT_Built_Model_KerInh_gen
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)
namespace GlobalTheory.LvT.Built.Model.KerInh
theorem _root_.solution (i : ℕ) (h0 : (B.I.S i).Free) (h1 : (B.I.S (i+1)).Free) (b : (B.I.S i).β) (b' : (B.I.S (i+1)).β) (g : (B.I.S i).G b) (g' : (B.I.S (i+1)).G b') (d : (B.I.S i).D b) (d' : (B.I.S (i+1)).D b') :
    kk B i b b' (g • d) (g' • d') = (B.I.S (i + 1)).rho B.emb (B.lam (i + 1)) b' g' ∘ₗ kk B i b b' d d' ∘ₗ (B.I.S i).rho B.emb (B.lam i) b g⁻¹ := by
  unfold kk
  rw [mv_act _ h0, mv_act _ h1]
  exact gen _ _ _ _ _ _ _
end GlobalTheory.LvT.Built.Model.KerInh
