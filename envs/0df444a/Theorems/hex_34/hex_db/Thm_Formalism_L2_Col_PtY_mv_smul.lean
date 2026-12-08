-- Prove2me | Theorems.hex_34.hex_db.Thm_Formalism_L2_Col_PtY_mv_smul
-- name    : Formalism.L2.Col.PtY.mv_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:25.861495+00:00
-- url     : https://prove2.me/theorems/34dbe34d-4c06-549d-a277-502ab7a06419
-- title:
--   Pt Y: mv smul
-- statement:
--   The Pt Y construction uses the mv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DilYStab.lean#L64-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DilYStab.lean#L64-L76

import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Definitions.hex_01.hex_e9.Def_Formalism_LocalToGlobal_Columns_DilYStab
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_26.hex_89.Thm_Formalism_L2_Col_DecoF_mv_smul
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {u : Pr.Word} {m2 j : ℕ}
attribute [local instance] ptYAct

theorem Formalism.L2.Col.PtY.mv_smul {b : L.β j} (g : ((chFY W sel mu cst L u m2 j).mem b).G) (x : PtY W cst L u m2 j b)
    (d' : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs) :
    PtY.mv (((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g x) (grpDeco g • d') =
      ((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g (x.mv d') := by sorry
