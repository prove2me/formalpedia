-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.locP_Lsh_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:01.321904+00:00
-- url     : https://prove2.me/submissions/87fcb3f1-8127-44c3-8aab-9ddcc361c97f

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_5a.hex_e8.Thm_GlobalTheory_TransLoc_localization_le_of_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution {d : Deco E n ST ∅} (hd : d.Ok) {T : ℕ} (hT : ∀ P ∈ ST, (T : 𝓞 E) ∈ P.asIdeal)
    {Q : HeightOneSpectrum (𝓞 E)} (hQ : (T : 𝓞 E) ∉ Q.asIdeal) : localization₂ Q.asIdeal d.Lsh = localization₂ Q.asIdeal d.N :=
  le_antisymm (localization_le_of_smul_mem hQ fun _ hx => hd.smul_Lsh_mem_N (fun P => by rw [map_natCast]; exact hT P.1 P.2) hx)
    (localization_le_of_smul_mem (one_notMem Q) fun x hx => by rw [one_smul]; exact hd.N_le_Lsh hx)
end GlobalTheory.LvT.Built.ValLat
