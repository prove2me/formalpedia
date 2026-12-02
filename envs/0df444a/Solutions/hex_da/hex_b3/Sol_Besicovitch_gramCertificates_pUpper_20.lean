-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:16.951638+00:00
-- url     : https://prove2.me/submissions/86c1323d-df92-40e6-b513-112d335d309f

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
    (gramCertificates 20).pUpper = 3 / 4 := rfl
end Besicovitch
