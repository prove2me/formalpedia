-- Prove2me | solution 1 for GlobalTheory.TorRef.polDescSt_of_polMapSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:00.252549+00:00
-- url     : https://prove2.me/submissions/f927b573-aee1-4d49-8e7a-383442b28ce2

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbeddingStatement
import Definitions.hex_bc.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenEmbeddingOfLevelOneStatement
import Definitions.hex_96.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMap
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_T_exists_generic_fibre_open_embedding
import Theorems.hex_60.hex_57.Thm_GlobalTheory_T_open_embedding_of_level_one
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : PolMapSt → PolDescSt := by
  intro hPM E _ _ _ H D Xo s l hg Z BD φ m hA htw hall c
  exact GlobalTheory.T.open_embedding_of_level_one E H D Xo s l hg c (Z c) hA (hall c).1
    (GlobalTheory.T.exists_generic_fibre_open_embedding E H D l (Xo l) Z BD φ m hPM htw (fun c => (hall c).2) c)
end GlobalTheory.TorRef
