-- Prove2me | Theorems.hex_27.hex_a0.Thm_GlobalTheory_LvT_Built_ValLat_delAtr_off
-- name    : GlobalTheory.LvT.Built.ValLat.delAtr_off
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:18:24.232944+00:00
-- url     : https://prove2.me/theorems/27a0b6b7-75c6-5be7-8f44-d40774c924ad
-- title:
--   Val Lat: del Atr off
-- statement:
--   The Val Lat construction uses the del Atr off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L271-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L271-L290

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.LvT.Built.ValLat.delAtr_off {K ι : Type} [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K) (lam : ι → DomWeight n)
    {d d' : Deco E n ST ∅} (hd : d.Ok) (hd' : d'.Ok) {T : ℕ} (hT : ∀ P ∈ ST, (T : 𝓞 E) ∈ P.asIdeal)
    (h : SameOff ST d.N d'.N) {w : HeightOneSpectrum (𝓞 K)} (hw : (T : 𝓞 K) ∉ w.asIdeal) :
    localization₂ w.asIdeal (delAtr emb lam d.Lsh) = localization₂ w.asIdeal (delAtr emb lam d'.Lsh) := by sorry
