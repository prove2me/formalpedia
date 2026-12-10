-- Prove2me | Theorems.hex_01.hex_fe.Thm_Formalism_L2_Col_Sc_Fr_tilPtY_deco
-- name    : Formalism.L2.Col.Sc.Fr.tilPtY_deco
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:14:46.152432+00:00
-- url     : https://prove2.me/theorems/01fe85bb-fd9a-5bbb-a3a3-e6eda2e0b5b6
-- title:
--   Fr: til Pt Y deco
-- statement:
--   The Fr construction uses the til Pt Y deco property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StabilizerMapTopIndexAlt.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StabilizerMapTopIndexAlt.lean#L36-L36

import Definitions.hex_94.hex_e6.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAltAlt
import Definitions.hex_6d.hex_7e.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAlt
import Theorems.hex_2f.hex_f0.Thm_Formalism_L2_Col_tilPtY_deco
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.Sc Formalism.L2.Col.Sc.Fr
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Col Formalism.L2.Col.Sc
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} (cst : LocCst X (rowSG Pr sel mu)) (L₀ : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (u : Pr.Word) (m2 : ℕ)
  (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG') (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
attribute [local instance] ptYAct
variable (hm : R.m = m2 + 2) (F : TopFr sel mu u hSG)

theorem Formalism.L2.Col.Sc.Fr.tilPtY_deco (d : DecoSet X.E (R.N R.m - 1) ∅ SG') : (tilPtY W cst L₀ u m2 Λt Θt hSG hm F d).deco = tilR hSG u d := by sorry
