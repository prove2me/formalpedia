-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.exists_muIsW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:14:33.572829+00:00
-- url     : https://prove2.me/submissions/7d268881-eb3e-42e1-ad49-544fba53fc6b

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_23.hex_90.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_adapt
import Theorems.hex_9d.hex_6c.Thm_GlobalTheory_Mem_Top_Inh_exists_muIs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
theorem solution (B : Base) (hB : StagesInhab.HasLetters B.toPre) (f : Fr B.toPre) (T : TwDat B) (Wt : Set B.places.Pl)
    (hc : ∀ w, B.places.conj w ∈ Wt ↔ w ∈ Wt) (hs : ∀ w ∈ Wt, B.places.resChar w ∈ T.pl) (hu : ∀ w, w ∉ Wt → T.psi w = 1) :
    ∃ (C : Cols B) (W : _) (V : _) (S : _) (N : _) (G : _) (xi : C.Tup → HChar B.host.E), MuIsW ⟨B, C, W, V, S, N, G⟩ f T Wt xi := by
  classical
  obtain ⟨C, W₀, V₀, S₀, N₀, G, xi, h⟩ := Inh.exists_muIs B hB f T
  let W : RowsRest B C :=
    { W₀ with
      muAt := fun w => if w ∈ Wt then W₀.muTw w else C.mu0
      muAt_conj := fun w => by simp only [hc, W₀.muTw_conj]
      muAt_or := fun w => by split_ifs <;> simp }
  obtain ⟨N, -⟩ := GaloisStage.exists_nStage_adapt B _ W N₀.toLocStage
  exact ⟨C, GaloisStage.adapt W, { V₀ with }, { S₀ with }, N, G, xi, h.inj, h.range, h.mu0, h.star, h.star', h.tw,
    fun w hw => if_pos hw, fun w hw => if_neg hw, hs, hu⟩
