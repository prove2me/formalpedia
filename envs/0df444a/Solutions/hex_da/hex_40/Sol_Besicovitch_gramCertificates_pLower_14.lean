-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:18.260343+00:00
-- url     : https://prove2.me/submissions/e196f313-f78f-4555-8512-9964f04e3e6f

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 14).pLower = 3 / 5 := rfl
end Besicovitch
